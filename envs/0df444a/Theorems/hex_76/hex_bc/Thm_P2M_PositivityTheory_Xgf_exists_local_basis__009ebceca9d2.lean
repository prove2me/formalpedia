-- Prove2me | Theorems.hex_76.hex_bc.Thm_P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2
-- name    : P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:37.232507+00:00
-- url     : https://prove2.me/theorems/76bc2c23-9719-54a8-a648-1b540248544c
-- title:
--   P2 M Positivity Theory Xgf exists local basis  009ebceca9d2: P2 M Positivity Theory Xgf exists local basis  009ebceca9d2
-- statement:
--   The P2 M Positivity Theory Xgf exists local basis  009ebceca9d2 construction uses the P2 M Positivity Theory Xgf exists local basis  009ebceca9d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DLocBasis.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/DLocBasis.lean#L10-L19

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_1e.hex_ea.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DOkBasis
import Definitions.hex_2f.hex_c8.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DLocBasis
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
open PositivityTheory PositivityTheory.Xgf

theorem P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2 : ∀ (E : Type) [Field E] [NumberField E] (M : Type) [AddCommGroup M] [Module (𝓞 E) M] [Module.Finite (𝓞 E) M] [Module.IsTorsionFree (𝓞 E) M] (I : Type) [Fintype I] (ℓ : ℕ), ℓ.Prime → Fintype.card I = Module.finrank (𝓞 E) M → ∃ x : I → M, IsLocBasis (𝓞 E) ℓ x := by sorry

alias «PositivityTheory».«Xgf».«exists_local_basis'» := P2M_PositivityTheory_Xgf_exists_local_basis__009ebceca9d2
