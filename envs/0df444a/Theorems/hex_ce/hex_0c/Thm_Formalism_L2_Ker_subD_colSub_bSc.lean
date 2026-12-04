-- Prove2me | Theorems.hex_ce.hex_0c.Thm_Formalism_L2_Ker_subD_colSub_bSc
-- name    : Formalism.L2.Ker.subD_colSub_bSc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:56:05.753752+00:00
-- url     : https://prove2.me/theorems/ce0c4846-c6ee-520b-9fe8-f56451a9644e
-- title:
--   Ker: sub D col Sub b Sc
-- statement:
--   The Ker construction uses the sub D col Sub b Sc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/JetsRationalOfKernelRationality.lean#L111-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/JetsRationalOfKernelRationality.lean#L111-L123

import Mathlib
import Definitions.hex_94.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_JetFieldLeKR
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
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
open MvPolynomial Formalism.L2.DIV
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}
open Classical

theorem Formalism.L2.Ker.subD_colSub_bSc (τ : ι) (x : K) (Q : Pol K ι a) :
    subD K ι a b (colSub (bSc a τ x) Q) = aeval (fun i => C (scU a b τ x i) * X i) (subD K ι a b Q) := by sorry
