-- Prove2me | Theorems.hex_d0.hex_d7.Thm_P2M_Formalism_L2_Col_isUnit_reduction_mul_iff__cb1b26f0f23b
-- name    : P2M_Formalism_L2_Col_isUnit_reduction_mul_iff__cb1b26f0f23b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T20:42:47.150611+00:00
-- url     : https://prove2.me/theorems/d0d7d5ba-ea6a-509b-9e40-19714f4f11d5
-- title:
--   P2 M Formalism L2 Col is Unit reduction mul iff  cb1b26f0f23b: P2 M Formalism L2 Col is Unit reduction mul iff  cb1b26f0f23b
-- statement:
--   The P2 M Formalism L2 Col is Unit reduction mul iff  cb1b26f0f23b construction uses the P2 M Formalism L2 Col is Unit reduction mul iff  cb1b26f0f23b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ExistsNeZeroOfFirstUnfoldingNeZero.lean#L17-L28

import Definitions.hex_53.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainTwAux
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_91.hex_86.Def_Formalism_LocalToGlobal_Columns_ExistsNeZeroOfFirstUnfoldingNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem P2M_Formalism_L2_Col_isUnit_reduction_mul_iff__cb1b26f0f23b {u y : E} (hu0 : u ≠ 0) (hu : IntAt P u) (hu' : IntAt P u⁻¹) :
    IsUnit (redP P (y * u)) ↔ IsUnit (redP P y) := by sorry

alias «Formalism».«L2».«Col».«isUnit_reduction_mul_iff₂» := P2M_Formalism_L2_Col_isUnit_reduction_mul_iff__cb1b26f0f23b
