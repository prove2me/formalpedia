-- Prove2me | Theorems.hex_ad.hex_3c.Thm_GlobalTheory_GLTwoHecke_wy_val
-- name    : GlobalTheory.GLTwoHecke.wy_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:03.912469+00:00
-- url     : https://prove2.me/theorems/ad3c9ddd-edff-5c08-94ea-c0ccbd807ca6
-- title:
--   GLTwo Hecke: wy val
-- statement:
--   The GLTwo Hecke construction uses the wy val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Gl2LocalToAdelicEmbedding.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Gl2LocalToAdelicEmbedding.lean#L33-L33

import Mathlib
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameGLTwoDecomposition
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_07.hex_2e.Def_Formalism_PeriodIntegrals_CuspInfChar
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.GLTwoHecke
variable {R : Type} [CommRing R]

theorem GlobalTheory.GLTwoHecke.wy_val : (wy R).1 = !![0, 1; 1, 0] := by sorry

attribute [defeq] GlobalTheory.GLTwoHecke.wy_val
