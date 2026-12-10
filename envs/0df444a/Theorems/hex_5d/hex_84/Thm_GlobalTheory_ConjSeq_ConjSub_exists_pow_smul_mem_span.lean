-- Prove2me | Theorems.hex_5d.hex_84.Thm_GlobalTheory_ConjSeq_ConjSub_exists_pow_smul_mem_span
-- name    : GlobalTheory.ConjSeq.ConjSub.exists_pow_smul_mem_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T11:37:26.869621+00:00
-- url     : https://prove2.me/theorems/5d84af58-2a0c-5292-b9f7-857d57d83e50
-- title:
--   Conj Sub: exists pow smul mem span
-- statement:
--   The Conj Sub construction uses the exists pow smul mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeSubbundleExists.lean#L54-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeSubbundleExists.lean#L54-L98

import Mathlib
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_89.hex_e6.Thm_GlobalTheory_ConstFam_exists_pow_smul_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
open GlobalTheory GlobalTheory.ConjSeq GlobalTheory.ConjSeq.ConjSub
open GlobalTheory.Published.AbelianDeRham (bcMor)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul)

theorem GlobalTheory.ConjSeq.ConjSub.exists_pow_smul_mem_span {R R' : Type} {M M' : Type*} [CommRing R] [CommRing R']
    [Algebra R R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] (r : R)
    [IsLocalization.Away r R'] (f : M →ₛₗ[algebraMap R R'] M')
    (hf : Function.Bijective (liftSemi f)) {σ : R →+* R} {σ' : R' →+* R'} (Φ : M →ₛₗ[σ] M)
    (Φ' : M' →ₛₗ[σ'] M') (hΦ : ∀ m, f (Φ m) = Φ' (f m)) (x : M)
    (hx : f x ∈ Submodule.span R' (Set.range Φ')) :
    ∃ n : ℕ, r ^ n • x ∈ Submodule.span R (Set.range Φ) := by sorry
