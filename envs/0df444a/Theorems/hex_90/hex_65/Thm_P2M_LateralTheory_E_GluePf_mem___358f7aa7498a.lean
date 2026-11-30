-- Prove2me | Theorems.hex_90.hex_65.Thm_P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
-- name    : P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:24:50.700501+00:00
-- url     : https://prove2.me/theorems/906508c3-4d46-5f3d-ac11-adc222ab9d16
-- title:
--   P2 M Lateral Theory E Glue Pf mem   358f7aa7498a: P2 M Lateral Theory E Glue Pf mem   358f7aa7498a
-- statement:
--   The P2 M Lateral Theory E Glue Pf mem   358f7aa7498a construction uses the P2 M Lateral Theory E Glue Pf mem   358f7aa7498a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L45-L47

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem P2M_LateralTheory_E_GluePf_mem___358f7aa7498a {X : Scheme.{0}} (U : X.Opens) (p : U) : U.ι p ∈ U := by sorry

alias «LateralTheory».«E».«GluePf».«mem_ι» := P2M_LateralTheory_E_GluePf_mem___358f7aa7498a
