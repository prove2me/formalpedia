-- Prove2me | Theorems.hex_b8.hex_1d.Thm_GlobalTheory_TwistLG_localGlobal_twist_at
-- name    : GlobalTheory.TwistLG.localGlobal_twist_at
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:24:30.601486+00:00
-- url     : https://prove2.me/theorems/b81d1d9f-a5bf-5587-b47c-18f48626f400
-- title:
--   Twist LG: local Global twist at
-- statement:
--   The Twist LG construction uses the local Global twist at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalInvariantsMatchSemisimple.lean#L138-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalInvariantsMatchSemisimple.lean#L138-L230

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
import Definitions.hex_91.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimple
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
open GlobalTheory GlobalTheory.TwistLG
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.TwistLG.localGlobal_twist_at (hLP : TieLP N A) (hAut : TieAut N A) (hGal : TieGal N A) (hG : exists_galois_rep_local_global_compatible N A)
    (hAN : JacquetShalikaStrongMultOne N A) (i : N.Loc) (a : ℕ) (ha : 1 ≤ a) (π : A.CG a) (s : ℝ)
    (hcsd : A.csd (A.tw π A.etaT)) (hralg : A.ralg (A.tw π A.etaT)) (hs : ∃ m : ℤ, s = (m : ℝ) + 1 / 2)
    (ρ : G H.E N.Om →* GL (Fin a) (N.O i)) (hρ : GlobalTheory.LocalInv.Cont N i ρ)
    (hss : IsSSRep (mapRep (algebraMap (N.O i) (Kf N i)) ρ))
    (hM : GlobalTheory.LocalInv.Matches N A i ρ π (s + (1 - (a : ℝ)) / 2)) (w : PlE H) :
    GlobalTheory.LocalInv.wd N A i ρ w = A.lpTw (A.locG π w) (s + (1 - (a : ℝ)) / 2) ∧
      (w ∈ placesOver H.E (N.l i) → GlobalTheory.LocalInv.DeRham N A i ρ w) := by sorry
