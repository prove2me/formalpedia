-- Prove2me | Theorems.hex_7d.hex_03.Thm_Formalism_L2_Ker_anaTopD_of
-- name    : Formalism.L2.Ker.anaTopD_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:49:56.61148+00:00
-- url     : https://prove2.me/theorems/7d03d043-3d26-5070-b415-3d04f6d6bc6e
-- title:
--   Ker: ana Top D of
-- statement:
--   The Ker construction uses the ana Top D of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L306-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L306-L308

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem Formalism.L2.Ker.anaTopD_of {X : Fields} (A : Amb X) {R : Ranks} {m2 : ℕ} (hm : R.m = m2 + 2) {Sall : Finset (HeightOneSpectrum (𝓞 X.E))} {D : ℕ} {dg : X.Tau → ℕ}
    (h : A.AnaStepD (R.N (m2 + 1)) (R.N (m2 + 1 + 1)) Sall D dg) : A.AnaStepD (R.N (m2 + 1)) (R.N R.m) Sall D dg := by sorry
