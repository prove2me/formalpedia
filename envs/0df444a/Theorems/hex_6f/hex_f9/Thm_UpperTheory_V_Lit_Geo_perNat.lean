-- Prove2me | Theorems.hex_6f.hex_f9.Thm_UpperTheory_V_Lit_Geo_perNat
-- name    : UpperTheory.V.Lit.Geo.perNat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T00:46:46.629541+00:00
-- url     : https://prove2.me/theorems/6ff9d7ee-9162-5896-928e-c1b3f699c528
-- title:
--   Geo: per Nat
-- statement:
--   The Geo construction uses the per Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PerNat.lean#L92-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/LieGeometryGrowth/PerNat.lean#L92-L141

import Definitions.hex_9e.hex_20.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_FNonneg
import Definitions.hex_df.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LieGeometryGrowth_PerNat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Lit.Geo
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open scoped TensorProduct

theorem UpperTheory.V.Lit.Geo.perNat :
    PerNat := by sorry
