-- Prove2me | Theorems.hex_af.hex_c1.Thm_Formalism_L2_Geo_exists_tauEmb_iff
-- name    : Formalism.L2.Geo.exists_tauEmb_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:50.779359+00:00
-- url     : https://prove2.me/theorems/afc1533f-374d-4b0f-906a-db14d4fdf7bf
-- title:
--   Geo: exists tau Emb iff
-- statement:
--   The Geo construction uses the exists tau Emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/CmTypeMeetsConjugatePair.lean#L24-L33

import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.Geo

theorem Formalism.L2.Geo.exists_tauEmb_iff (D : D7) (g : D.R.GG) :
    (∃ τ0 : D.what₂.Tau, D.host.emb g = DV.tauEmb D τ0) ↔ g ∈ D.R.Psi := by sorry
