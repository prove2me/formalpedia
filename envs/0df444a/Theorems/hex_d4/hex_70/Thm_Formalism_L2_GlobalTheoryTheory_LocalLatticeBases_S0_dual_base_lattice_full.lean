-- Prove2me | Theorems.hex_d4.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_base_lattice_full
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dual_base_lattice_full
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:17:39.930163+00:00
-- url     : https://prove2.me/theorems/d470be3f-755d-5a35-8c36-0f25d09b92cf
-- title:
--   S0: dual base lattice full
-- statement:
--   The S0 construction uses the dual base lattice full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/StabiliserOfLocalTransport.lean#L40-L53

import Definitions.hex_0f.hex_f0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PKerAtP
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_8b.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_StabiliserOfLocalTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms Matrix Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word} {i : ℕ} {hi : i ≤ D.R.m}
set_option maxHeartbeats 1000000

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.dual_base_lattice_full (K : ClsTied u i hi) :
    Formalism.L2.GlobalTheoryTheory.Comp.IsLat (Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D i hi) K.lev.Lb) := by sorry
