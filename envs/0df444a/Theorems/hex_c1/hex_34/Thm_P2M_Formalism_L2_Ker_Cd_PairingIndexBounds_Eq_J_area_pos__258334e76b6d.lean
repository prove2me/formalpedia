-- Prove2me | Theorems.hex_c1.hex_34.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:52:15.88983+00:00
-- url     : https://prove2.me/theorems/c134a59d-f913-5817-ba11-ed2fa9b7cf10
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J area pos  258334e76b6d: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J area pos  258334e76b6d
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J area pos  258334e76b6d construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J area pos  258334e76b6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemStandardThetaLatticeIffAdelicIdeal.lean#L81-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/MemStandardThetaLatticeIffAdelicIdeal.lean#L81-L86

import Definitions.hex_de.hex_46.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ConstCopies
import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_7a.hex_11.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemStandardThetaLatticeIffAdelicIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Car}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Cd.Base D cc δ)
include B

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d : 0 < TaylorLogMetric.area (TaylorLogMetric.tor0 D cc δ).abelian₂ := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«J».«area_pos'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_area_pos__258334e76b6d
