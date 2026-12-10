-- Prove2me | Theorems.hex_68.hex_c5.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_ThSp_of__a76f6aeb6c65
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_ThSp_of__a76f6aeb6c65
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:46:30.664548+00:00
-- url     : https://prove2.me/theorems/68c5acdc-2ff8-5441-8033-1eda801e26f5
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq mem Th Sp of  a76f6aeb6c65: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq mem Th Sp of  a76f6aeb6c65
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq mem Th Sp of  a76f6aeb6c65 construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq mem Th Sp of  a76f6aeb6c65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/NormOneUnitIdealAlt.lean#L20-L25

import Definitions.hex_27.hex_ad.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_Reduction
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Definitions.hex_12.hex_46.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_StdLat
import Definitions.hex_77.hex_c6.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_NormOneUnitIdealAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions Formalism.L2.Th1.H

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_ThSp_of__a76f6aeb6c65 (D : Car) (T : TaylorLogMetric.Tor D) {N N' : ℕ} (La' : AddSubgroup (TaylorLogMetric.VC D N N'))
    (G : TaylorLogMetric.VC D N N' → ℂ)
    (h : G ∈ Formalism.L2.Th1.H.Th (Ker.formV (TaylorLogMetric.area T.abelian₂) D.what₂.Tau N N') (TaylorLogMetric.al D T) La') :
    G ∈ TaylorLogMetric.ThSp D T La' := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«mem_ThSp_of'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_mem_ThSp_of__a76f6aeb6c65
