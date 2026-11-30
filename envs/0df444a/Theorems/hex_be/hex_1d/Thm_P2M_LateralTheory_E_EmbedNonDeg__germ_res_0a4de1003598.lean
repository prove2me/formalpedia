-- Prove2me | Theorems.hex_be.hex_1d.Thm_P2M_LateralTheory_E_EmbedNonDeg__germ_res_0a4de1003598
-- name    : P2M_LateralTheory_E_EmbedNonDeg__germ_res_0a4de1003598
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:03.761731+00:00
-- url     : https://prove2.me/theorems/be1d8f62-9d6d-51bf-96ac-122c191dea97
-- title:
--   P2 M Lateral Theory E Embed Non Deg  germ res 0a4de1003598: P2 M Lateral Theory E Embed Non Deg  germ res 0a4de1003598
-- statement:
--   The P2 M Lateral Theory E Embed Non Deg  germ res 0a4de1003598 construction uses the P2 M Lateral Theory E Embed Non Deg  germ res 0a4de1003598 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmbedNonDegOf.lean#L9-L12

import Definitions.hex_fe.hex_c4.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDeg
import Definitions.hex_2d.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_EmbedNonDegOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.StandardEtaleChartsIdempotentGluing LateralTheory.E.ChartsGeom_vpaPf
  LateralTheory.E.GeometricData
open LateralTheory LateralTheory.E LateralTheory.E.EmbedNonDeg₂

theorem P2M_LateralTheory_E_EmbedNonDeg__germ_res_0a4de1003598 {Z : Scheme.{0}} [IsIntegral Z] (U W : Z.Opens) (h : W ≤ U) [Nonempty U] [Nonempty W]
    (s : Γ(Z, U)) : Z.germToFunctionField W (Z.presheaf.map (homOfLE h).op s) = Z.germToFunctionField U s := by sorry

alias «LateralTheory».«E».«EmbedNonDeg₂».«germ_res» := P2M_LateralTheory_E_EmbedNonDeg__germ_res_0a4de1003598
