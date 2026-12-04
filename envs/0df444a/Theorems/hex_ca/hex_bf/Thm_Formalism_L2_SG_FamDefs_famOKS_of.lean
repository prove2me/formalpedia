-- Prove2me | Theorems.hex_ca.hex_bf.Thm_Formalism_L2_SG_FamDefs_famOKS_of
-- name    : Formalism.L2.SG.FamDefs.famOKS_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T13:04:43.673326+00:00
-- url     : https://prove2.me/theorems/cabf1724-3124-5ecc-8167-78ec1923c57e
-- title:
--   Fam Defs: fam OKS of
-- statement:
--   The Fam Defs construction uses the fam OKS of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L261-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FamDefs.lean#L261-L322

import Mathlib
import Definitions.hex_c5.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGLocModel
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.FamDefs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic
variable {D : D7} {X : HidaSetting D} {Y : Full X} {u u' : D.what₂.Word}

theorem Formalism.L2.SG.FamDefs.famOKS_of {Cl Nu : Type} {TS : Set (TauC Y u u')} {cls : TauC Y u u' → Cl} {nml : TauC Y u u' → Nu}
    (N : PN.NGData (TauC Y u u') D.host.E D.R.rS Cl Nu) (γ : PN.Pts D.host.E D.R.rS) (S : Finset (Cl × Nu))
    (AAre : ℝ) (amp : ∀ L : PN.LocalNG Cl Nu, (∀ p, L.D p) → ℂ) (Fm : LocFam (zOf Y) Cl Nu)
    (hFT : FamTie TS cls nml γ Fm)
    (hRel : ∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta ((zOf Y).M p)))
    (hTerm : ∀ p ∈ Fm.P, ∃ (d : Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), IsTermOver (Fm.FP p) d t)
    (hDs : ∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) (hrw : ∀ c, 0 ≤ Fm.rw c)
    (hG6 : LocalLowerBoundAllCosets D.R.k D.R.rS 9) (hG5 : OrbitFamilyIdentityAt Fm Fm.V0) (hH : N.Hh γ = Fm.toL.Htot)
    (hWpos : 0 < Fm.toL.ngenTot) (hWle : Fm.toL.ngenTot ≤ AAre * 2 * N.Hh γ ^ PN.eN D.R.rS * N.n γ)
    (htie : ∀ x ∈ S, N.a2 x.1 γ x.2 = a2W Fm.toL (amp Fm.toL) x.1 x.2) :
    FamOKS N γ S 9 AAre amp Fm := by sorry
