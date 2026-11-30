-- Prove2me | Theorems.hex_bd.hex_94.Thm_P2M_GlobalTheory_T_exists_local_basis__f9f5dd94ba66
-- name    : P2M_GlobalTheory_T_exists_local_basis__f9f5dd94ba66
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:39.021241+00:00
-- url     : https://prove2.me/theorems/bd94a705-0a12-52d4-9a67-ef1399ff540b
-- title:
--   P2 M Global Theory T exists local basis  f9f5dd94ba66: P2 M Global Theory T exists local basis  f9f5dd94ba66
-- statement:
--   The P2 M Global Theory T exists local basis  f9f5dd94ba66 construction uses the P2 M Global Theory T exists local basis  f9f5dd94ba66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsLocalBasisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_3c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasis
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsLocalBasisStatement
import Theorems.hex_da.hex_8c.Thm_P2M_GlobalTheory_CompanionTheory_Relay_exists_local_basis__f1a608e3dcfd
import Theorems.hex_76.hex_bc.Thm_P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_local_basis__f9f5dd94ba66 : ∀ (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M] [Module.IsTorsionFree (𝓞 E) M] (I : Type) [Fintype I] (ℓ : ℕ), ℓ.Prime → Fintype.card I = Module.finrank (𝓞 E) M → ∃ x : I → M, IsLocBasis (𝓞 E) ℓ x := by sorry

alias «GlobalTheory».«T».«exists_local_basis'» := P2M_GlobalTheory_T_exists_local_basis__f9f5dd94ba66
