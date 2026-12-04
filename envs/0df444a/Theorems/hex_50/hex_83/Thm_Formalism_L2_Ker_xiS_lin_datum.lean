-- Prove2me | Theorems.hex_50.hex_83.Thm_Formalism_L2_Ker_xiS_lin_datum
-- name    : Formalism.L2.Ker.xiS_lin_datum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:31:33.574056+00:00
-- url     : https://prove2.me/theorems/5083074c-5dc2-5c69-888f-dfec3a1c9d3a
-- title:
--   Ker: xi S lin datum
-- statement:
--   The Ker construction uses the xi S lin datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/AlternatingFormStandardHermitian.lean#L26-L29

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.xiS_lin_datum (H : Sesq V) (α : V → ℂ) (vol : ℝ) (SA SB : Finset V) (a : ℂ) (Φ Φ' e : V → ℂ) (z : V) :
    xiS H α vol SA SB (fun t => a * Φ t + Φ' t) e z = a * xiS H α vol SA SB Φ e z + xiS H α vol SA SB Φ' e z := by sorry
