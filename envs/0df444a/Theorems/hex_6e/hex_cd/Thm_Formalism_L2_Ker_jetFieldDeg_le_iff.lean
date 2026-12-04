-- Prove2me | Theorems.hex_6e.hex_cd.Thm_Formalism_L2_Ker_jetFieldDeg_le_iff
-- name    : Formalism.L2.Ker.jetFieldDeg_le_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:39:32.349488+00:00
-- url     : https://prove2.me/theorems/6ecdc12f-adcf-590d-997b-c18a633fe8c0
-- title:
--   Ker: jet Field Deg le iff
-- statement:
--   The Ker construction uses the jet Field Deg le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L263-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L263-L267

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions

theorem Formalism.L2.Ker.jetFieldDeg_le_iff {X : Fields} (A : Amb X) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ) (dg : X.Tau → ℕ) (k : IntermediateField ℚ ℂ) :
    A.jetFieldDeg a b Sall D dg ≤ k ↔ ∀ z ∈ A.jetSetDeg a b Sall D dg, z ∈ k := by sorry
