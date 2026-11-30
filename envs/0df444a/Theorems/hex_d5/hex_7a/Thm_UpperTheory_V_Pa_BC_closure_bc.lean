-- Prove2me | Theorems.hex_d5.hex_7a.Thm_UpperTheory_V_Pa_BC_closure_bc
-- name    : UpperTheory.V.Pa.BC.closure_bc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:45:44.569841+00:00
-- url     : https://prove2.me/theorems/d57af333-f269-5a5b-a466-ff8e1e3b3eda
-- title:
--   BC: closure bc
-- statement:
--   The BC construction uses the closure bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/ClosureBc.lean#L64-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/ClosureBc.lean#L64-L132

import Definitions.hex_7e.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinDefs
import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_24.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_FinE
import Definitions.hex_d8.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_GChmap
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ClosureBc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct

theorem UpperTheory.V.Pa.BC.closure_bc :
    ∀ (n h : ℕ) (B B' : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [IsAdicComplete (maximalIdeal B) B] [Finite (ResidueField B)] [CommRing B'] [IsLocalRing B'] [IsNoetherianRing B'] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (D : GDet n B G) (χ : Fin n → G →* (ResidueField B)ˣ), D.IsCont (maximalIdeal B) → D.map (residue B) = GDet.ofChars χ → UpperTheory.V.CA.MultFree χ h → ∀ (g : B →+* B') [IsLocalHom g] (Z : Set (MonoidAlgebra B G)) (Z' : Set (MonoidAlgebra B' G)), (∀ z ∈ Z', z ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom G g '' {y | y ∈ D.chBar Z})) → ∀ z ∈ (D.map g).chBar Z', z ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom G g '' {y | y ∈ D.chBar Z}) := by sorry
