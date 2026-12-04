-- Prove2me | Theorems.hex_c8.hex_55.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_clsLatP_int
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLatP_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:27:28.261139+00:00
-- url     : https://prove2.me/theorems/c8557e94-e35a-5fd6-874d-0d9376e7fd8e
-- title:
--   Trace Integrality: cls Lat P int
-- statement:
--   The Trace Integrality construction uses the cls Lat P int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieInt.lean#L91-L95

import Definitions.hex_2c.hex_aa.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieLoc
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.UG IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.clsLatP_int {D : D7} (X : Formalism.L2.Herm.FullTied D) (u : D.what₂.Word) (c : (D.fm u).clsP) :
    ∀ x ∈ (X.atT u).lattice₂ c, x ∈ Formalism.MainNotions.flipTwoThree.dualSub D.sp.X' ((X.atT u).lattice₂ c) := by sorry
