-- Prove2me | Theorems.hex_cb.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localLattice_selfDual
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localLattice_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:43.205863+00:00
-- url     : https://prove2.me/theorems/cba56629-f0d0-59b8-982d-2bd3cf5c2682
-- title:
--   Trace Integrality: local Lattice self Dual
-- statement:
--   The Trace Integrality construction uses the local Lattice self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L199-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PClsTieP.lean#L199-L236

import Definitions.hex_f5.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTie
import Definitions.hex_4c.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.localLattice_selfDual {D : D7} (X : FullTied D) (u : D.what₂.Word) (c : (D.fm u).clsP) :
    Submodule.IsLattice D.host.E ((X.atT u).lattice₂ c) ∧ Formalism.MainNotions.flipTwoThree.LatT D.sp.X' 1 ((X.atT u).lattice₂ c) := by sorry
