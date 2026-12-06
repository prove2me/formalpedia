-- Prove2me | Theorems.hex_87.hex_07.Thm_GlobalTheory_GLTwoHecke_dg_val
-- name    : GlobalTheory.GLTwoHecke.dg_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:56.951591+00:00
-- url     : https://prove2.me/theorems/87079be1-9ce4-5faf-bc8f-3bb1707cf36e
-- title:
--   GLTwo Hecke: dg val
-- statement:
--   The GLTwo Hecke construction uses the dg val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Gl2LocalToAdelicEmbedding.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Gl2LocalToAdelicEmbedding.lean#L31-L31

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

theorem GlobalTheory.GLTwoHecke.dg_val (a b : Rˣ) : (dg a b).1 = !![(a : R), 0; 0, (b : R)] := by sorry

attribute [defeq] GlobalTheory.GLTwoHecke.dg_val
