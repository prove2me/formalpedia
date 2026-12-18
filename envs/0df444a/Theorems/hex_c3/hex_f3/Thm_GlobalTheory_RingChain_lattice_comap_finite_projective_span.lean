-- Prove2me | Theorems.hex_c3.hex_f3.Thm_GlobalTheory_RingChain_lattice_comap_finite_projective_span
-- name    : GlobalTheory.RingChain.lattice_comap_finite_projective_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:58:09.378487+00:00
-- url     : https://prove2.me/theorems/c3f3653a-0ef4-580b-b9bb-1a8e7d9e2a2e
-- title:
--   Ring Chain: lattice comap finite projective span
-- statement:
--   The Ring Chain construction uses the lattice comap finite projective span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComapFiniteProjectiveSpan.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeComapFiniteProjectiveSpan.lean#L12-L78

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_b5.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExtStatement
import Definitions.hex_e1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeComapFiniteProjectiveSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.lattice_comap_finite_projective_span : ∀ (B : Type) [CommRing B] [IsDomain B] (h : ℕ) (ϖ : B) (P : Submodule B (Fin h → B)) [Module.Finite B P] [Module.Projective B P], ϖ ≠ 0 → baseOf ϖ h ≤ P → ∃ T : Set B, T.Finite ∧ ∀ (A' : Type) [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] (g : A' →+* B), Function.Injective g → g.IsIntegral → T ⊆ Set.range g → Module.Finite A' (P.comap (piMap g (Fin h))) ∧ Module.Projective A' (P.comap (piMap g (Fin h))) ∧ P = Submodule.span B (piMap g (Fin h) '' (P.comap (piMap g (Fin h)) : Set (Fin h → A'))) := by sorry
