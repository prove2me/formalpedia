-- Prove2me | Theorems.hex_6f.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Flags_isExtOver_mk
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Flags.isExtOver_mk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:42:59.487339+00:00
-- url     : https://prove2.me/theorems/6f5d53b1-b773-5933-8d19-e9dbc19ea3fe
-- title:
--   Flags: is Ext Over mk
-- statement:
--   The Flags construction uses the is Ext Over mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelLeft.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelLeft.lean#L18-L23

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_de.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagBasisChangeIntegralStatement
import Definitions.hex_ea.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MinorRatioRegularOfInvertibleStatement
import Definitions.hex_cd.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChangeByUnitMatrixStatement
import Definitions.hex_fd.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagChartGenericFieldStatement
import Definitions.hex_d0.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameCoeffsRegularInChartStatement
import Definitions.hex_b0.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Flags

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Flags.isExtOver_mk (Ω K E : Type) [Field Ω] [Field K] [Algebra Ω K] [AddCommGroup E] [Module Ω E] :
    IsExtOver (algebraMap Ω K) (TensorProduct.mk Ω K E 1).toAddMonoidHom := by sorry
