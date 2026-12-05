-- Prove2me | Theorems.hex_d7.hex_8a.Thm_GlobalTheory_T_adelicPointLattice_fg_of_full
-- name    : GlobalTheory.T.adelicPointLattice_fg_of_full
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:27:48.318301+00:00
-- url     : https://prove2.me/theorems/d78a94ef-c41e-5415-8fc7-5a17164d6f39
-- title:
--   T: adelic Point Lattice fg of full
-- statement:
--   The T construction uses the adelic Point Lattice fg of full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeFgOfFullStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicPointLatticeFgOfFullStatement.lean#L9-L10

import Mathlib
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFull
import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_90.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicPointLatticeFgOfFullStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicPointLattice_fg_of_full : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} (Lb : Submodule (𝓞 E) (Fin N → E)), Module.Finite (𝓞 E) Lb → Submodule.span E (Lb : Set (Fin N → E)) = ⊤ → ∀ (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)), (latAd x Lb).FG := by sorry
