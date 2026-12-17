-- Prove2me | Theorems.hex_b0.hex_e0.Thm_GlobalTheory_CMComm_galTate_commute_of_hasCMBy
-- name    : GlobalTheory.CMComm.galTate_commute_of_hasCMBy
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:57:50.890992+00:00
-- url     : https://prove2.me/theorems/b0e05273-4490-5c78-9bcf-418c961ded69
-- title:
--   CMComm: gal Tate commute of has CMBy
-- statement:
--   The CMComm construction uses the gal Tate commute of has CMBy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGaloisImagesCommuteOfComplexMultiplica.lean#L90-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateModuleGaloisImagesCommuteOfComplexMultiplica.lean#L90-L102

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_fb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosed
import Definitions.hex_fc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeFiniteFinrank
import Definitions.hex_58.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentNumberFieldEndomorphismsTateModStatement
import Definitions.hex_da.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulMemSpanOrbitOfNumberFieldLatticeStatement
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGaloisImagesCommuteOfComplexMultiplica
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CMComm

theorem GlobalTheory.CMComm.galTate_commute_of_hasCMBy : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] (A : Over (Sp K)) [GrpObj A] [IsCommMonObj A], IsAbelianScheme A → ∀ (F : Type) [Field F] [NumberField F], HasCMBy A F → ∀ (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ σ τ : Ω ≃ₐ[K] Ω, galTate A l σ * galTate A l τ = galTate A l τ * galTate A l σ := by sorry
