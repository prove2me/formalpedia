-- Prove2me | Theorems.hex_75.hex_16.Thm_UpperTheory_Gal_InertialTypesAlt_polBot
-- name    : UpperTheory.Gal.InertialTypesAlt.polBot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T03:52:41.538239+00:00
-- url     : https://prove2.me/theorems/75168332-7f4d-521e-ab99-07a43f525d3d
-- title:
--   Inertial Types Alt: pol Bot
-- statement:
--   The Inertial Types Alt construction uses the pol Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PPolBot.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PPolBot.lean#L31-L34

import Definitions.hex_07.hex_24.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_ResEmbCompat
import Definitions.hex_53.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PPolBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt

theorem UpperTheory.Gal.InertialTypesAlt.polBot : PolBot := by sorry
