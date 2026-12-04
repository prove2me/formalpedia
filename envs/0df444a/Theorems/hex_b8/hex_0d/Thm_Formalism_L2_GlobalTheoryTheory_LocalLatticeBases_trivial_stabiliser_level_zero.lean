-- Prove2me | Theorems.hex_b8.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_trivial_stabiliser_level_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.trivial_stabiliser_level_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T18:28:09.643177+00:00
-- url     : https://prove2.me/theorems/b80ddea5-7728-581d-8067-577aea649e80
-- title:
--   Local Lattice Bases: trivial stabiliser level zero
-- statement:
--   The Local Lattice Bases construction uses the trivial stabiliser level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/AdelicFunctionExtendsFromClasses.lean#L104-L110

import Definitions.hex_85.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleStabilisersOfCompatibleForms
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionExtendsFromClasses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.trivial_stabiliser_level_zero (Tf : FormsTied D u) (x0 : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) :
    RndStabTriv (Tf.cls 0 (Nat.zero_le _)).lev x0 := by sorry
