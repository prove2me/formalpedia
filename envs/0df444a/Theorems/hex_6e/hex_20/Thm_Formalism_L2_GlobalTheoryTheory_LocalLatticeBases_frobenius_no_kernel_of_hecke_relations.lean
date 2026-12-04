-- Prove2me | Theorems.hex_6e.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_relations
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_no_kernel_of_hecke_relations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:25:20.48012+00:00
-- url     : https://prove2.me/theorems/6e205741-15c6-5502-9240-50cd0792f25c
-- title:
--   Local Lattice Bases: frobenius no kernel of hecke relations
-- statement:
--   The Local Lattice Bases construction uses the frobenius no kernel of hecke relations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L440-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfHeckeRamified.lean#L440-L446

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_no_kernel_of_hecke_relations (h1 : HeckeRelationsFamily) (hL : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → DnDilLoc Tf) :
    FrobeniusNoKernelFamily := by sorry
