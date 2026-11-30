-- Prove2me | Theorems.hex_d8.hex_7f.Thm_GlobalTheory_T_prod_idele_char_global_unit_eq_one
-- name    : GlobalTheory.T.prod_idele_char_global_unit_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:47:05.935236+00:00
-- url     : https://prove2.me/theorems/d87f5574-181e-5863-a4b3-9364e87d7e32
-- title:
--   T: prod idele char global unit eq one
-- statement:
--   The T construction uses the prod idele char global unit eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdIdeleCharGlobalUnitEqOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProdIdeleCharGlobalUnitEqOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_11.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdIdeleCharGlobalUnitEqOne
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_42.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocUnitApply
import Definitions.hex_c8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdIdeleCharGlobalUnitEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.NormCompat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_idele_char_global_unit_eq_one : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyComplex F] (B : Type) [CommGroup B] (ψ : Ideles F →* B), IsOpen (ψ.ker : Set (Ideles F)) → (∀ k : Fˣ, ψ (diagUnits F k) = 1) → ∀ (a : Fˣ) (T : Finset (HeightOneSpectrum (𝓞 F))), (∀ v ∉ T, ψ (locUnit F v a) = 1) → ∏ v ∈ T, ψ (locUnit F v a) = 1 := by sorry
