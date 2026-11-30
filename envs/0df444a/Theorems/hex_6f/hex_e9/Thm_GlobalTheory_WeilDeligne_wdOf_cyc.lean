-- Prove2me | Theorems.hex_6f.hex_e9.Thm_GlobalTheory_WeilDeligne_wdOf_cyc
-- name    : GlobalTheory.WeilDeligne.wdOf_cyc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:50:01.377806+00:00
-- url     : https://prove2.me/theorems/6fe9ffcd-33b8-5628-8aca-2c77dfb93408
-- title:
--   Weil Deligne: wd Of cyc
-- statement:
--   The Weil Deligne construction uses the wd Of cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeilDeligneParamMonodromyEqZeroIff.lean#L553-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeilDeligneParamMonodromyEqZeroIff.lean#L553-L564

import Mathlib
import Definitions.hex_cf.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CharpolyEqOfIsNilpotentSub
import Definitions.hex_01.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationApplyOfWild
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module IsNilpotent
open GlobalTheory GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.WeilDeligne.wdOf_cyc (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ι : Qbar l ≃+* ℂ) :
    wdOf h hl ι ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (cyc E Ω l)) =
      (WD.mk (WDRep.diag h fun _ : Fin 1 => 1)).lpTw 1 := by sorry
