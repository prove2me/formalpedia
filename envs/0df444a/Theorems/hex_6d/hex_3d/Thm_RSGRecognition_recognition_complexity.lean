-- Prove2me | Theorems.hex_6d.hex_3d.Thm_RSGRecognition_recognition_complexity
-- name    : RSGRecognition.recognition_complexity
-- status  : Open
-- author  : @sirawit
-- created : 2026-11-27T19:42:22.738874+00:00
-- url     : https://prove2.me/theorems/6d3d1e53-d46c-4d88-8795-33f5e2debd88
-- title:
--   Polynomial-time recognition or NP-hardness for RSG
-- statement:
--   For the class of all finite simple graphs with the full Loos conjugation law, decide RSG in deterministic polynomial time or prove that its recognition language is NP-hard under polynomial-time many-one reductions.
-- source:
--   RSG project, unrestricted recognition question.

import Definitions.hex_7d.hex_98.Def_rsg_recognition_core

namespace RSGRecognition

theorem recognition_complexity :
    InP rsgLanguage ∨ NPHard rsgLanguage := by sorry

end RSGRecognition
