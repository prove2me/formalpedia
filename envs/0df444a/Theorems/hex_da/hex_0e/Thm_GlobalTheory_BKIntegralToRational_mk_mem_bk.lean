-- Prove2me | Theorems.hex_da.hex_0e.Thm_GlobalTheory_BKIntegralToRational_mk_mem_bk
-- name    : GlobalTheory.BKIntegralToRational.mk_mem_bk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:08:19.078325+00:00
-- url     : https://prove2.me/theorems/da0e9e12-a4af-40be-bdfd-f8acbecd1c35
-- title:
--   BKIntegral To Rational: mk mem bk
-- statement:
--   The BKIntegral To Rational construction uses the mk mem bk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L114-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RestrictionH1MemBlochKato.lean#L114-L126

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_80.hex_f7.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerCrystallineCocycles
import Definitions.hex_af.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RestrictionH1MemBlochKato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction GlobalTheory.IndefiniteRowSideFullHecke.SelmerCrystallineCocycles
open GlobalTheory GlobalTheory.BKIntegralToRational
variable (D : D7) (i : D.ntw.Tw) (s : D.ntw.Sig i) (k : ℕ)
variable (ψ : GE D →* (D.ntw.Ok i k)ˣ) (v : PlE D.host) (hv : v ∈ placesOver D.host.E (D.ntw.l i))
  (hψ : ∀ σ ∈ decAt D v, ψ σ = 1)

theorem GlobalTheory.BKIntegralToRational.mk_mem_bk (bkP : BK D)
    (z : ReciprocityTheory.Gal.Z1 ((Gen.Trep i s k ψ).comp (Gen.DecV D.nd v).subtype))
    (c : ↥(Loc.GK (bkP.br i v hv).Kw) → Fin D.R.r → ↥(bkP.br i v hv).LL.1)
    (y : ↥(decAt D v) → Fin D.R.r → FractionRing (D.ntw.Ok i k))
    (hc : c ∈ Formalism.WeaklyAdmissibleFiltrations.finiteCocycles (Gen.PDv bkP i v hv) (Gen.repV bkP i v hv (Gen.Tgl i s)))
    (hy : ∀ g a, Gen.IsImgK bkP i v hv k (c ((bkP.br i v hv).e g) a) (y g a))
    (hz : ∀ g a, (z : ↥(decAt D v) → Fin D.R.r → KmodO (D.ntw.Ok i k)) g a =
      Submodule.Quotient.mk (y g a)) :
    (Submodule.Quotient.mk z : ReciprocityTheory.Gal.H1 _) ∈ Gen.bk bkP i s k ψ v := by sorry
