-- Prove2me | Theorems.hex_d4.hex_af.Thm_GlobalTheory_WeilDeligne_IsMonodromy_charpoly_wdMat
-- name    : GlobalTheory.WeilDeligne.IsMonodromy.charpoly_wdMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:21:32.207791+00:00
-- url     : https://prove2.me/theorems/d4afb670-2f5a-56a6-af44-0b3ed2d094b0
-- title:
--   Is Monodromy: charpoly wd Mat
-- statement:
--   The Is Monodromy construction uses the charpoly wd Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeilDeligneParamMonodromyEqZeroIff.lean#L278-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WeilDeligneParamMonodromyEqZeroIff.lean#L278-L311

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
variable {t t' : Ine (F := E) A →* Multiplicative ℤ_[l]} {r : G E Ω →* GL n (Qbar l)}
  {N N' : Matrix n n (Qbar l)} {φ φ' : Weil h}

theorem GlobalTheory.WeilDeligne.IsMonodromy.charpoly_wdMat (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (ht : IsTameChar t)
    (hN : IsMonodromy t r N) (hφ : deg φ = 1) (g : Weil h) :
    (wdMat t hφ r N g).charpoly = (r g : Matrix n n (Qbar l)).charpoly := by sorry
