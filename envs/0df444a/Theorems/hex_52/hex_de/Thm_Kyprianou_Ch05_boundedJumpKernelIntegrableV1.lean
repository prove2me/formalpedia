-- Prove2me | Theorems.hex_52.hex_de.Thm_Kyprianou_Ch05_boundedJumpKernelIntegrableV1
-- name    : Kyprianou.Ch05.boundedJumpKernelIntegrableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T11:34:29.20448+00:00
-- url     : https://prove2.me/theorems/52de4373-c7b6-45c4-a2bc-1cf5204a21a0
-- title:
--   Bounded continuous passage-test kernel is integrable under an integrable Levy tail
-- statement:
--   Bounded continuous passage-test kernel is integrable under an integrable Levy tail
-- source:
--   Kyprianou (2006), Theorem 5.7; finite-mean tail estimates.

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.boundedJumpKernelIntegrableV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (f : Real × Real → Real) (hf : Continuous f)
    (M : Real) (hbound : ∀ z : Real × Real, |f z| ≤ M)
    (hTI : IntegrableOn (fun y : Real => (Pi (Ioi y)).toReal) (Ici 0) volume)
    (hfin : ∀ᵐ y ∂volume.restrict (Ici (0 : Real)), Pi (Ioi y) < ⊤) :
    IntegrableOn (fun y : Real => ∫ z in Ioi y, f (z-y,y) ∂Pi) (Ici 0) volume := by sorry
