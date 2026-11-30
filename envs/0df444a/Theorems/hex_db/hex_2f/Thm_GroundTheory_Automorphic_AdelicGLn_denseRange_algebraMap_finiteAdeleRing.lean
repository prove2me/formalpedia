-- Prove2me | Theorems.hex_db.hex_2f.Thm_GroundTheory_Automorphic_AdelicGLn_denseRange_algebraMap_finiteAdeleRing
-- name    : GroundTheory.Automorphic.AdelicGLn.denseRange_algebraMap_finiteAdeleRing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:00:45.878612+00:00
-- url     : https://prove2.me/theorems/db2f51dd-5e84-585f-ac38-49b631bb1a08
-- title:
--   Adelic GLn: dense Range algebra Map finite Adele Ring
-- statement:
--   The Adelic GLn construction uses the dense Range algebra Map finite Adele Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/StrongApproximationSLDense.lean#L18-L38

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_03.hex_05.Def_GroundTheory_AutomorphicForms_StrongApproximationSLElementary
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AdelicGLn
variable (K : Type*) [Field K] [NumberField K]

theorem GroundTheory.Automorphic.AdelicGLn.denseRange_algebraMap_finiteAdeleRing :
    DenseRange (algebraMap K (FiniteAdeleRing (𝓞 K) K)) := by sorry
