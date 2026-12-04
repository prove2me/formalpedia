-- Prove2me | Theorems.hex_85.hex_81.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_smul_mulVec__ea70186e8c41
-- name    : P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_smul_mulVec__ea70186e8c41
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:03.907484+00:00
-- url     : https://prove2.me/theorems/858177cf-9852-533e-bad5-52b1095bd57c
-- title:
--   P2 M Formalism L2 Global Theory Theory Integral Lattice Density Rest C smul mul Vec  ea70186e8c41: P2 M Formalism L2 Global Theory Theory Integral Lattice Density Rest C smul mul Vec  ea70186e8c41
-- statement:
--   The P2 M Formalism L2 Global Theory Theory Integral Lattice Density Rest C smul mul Vec  ea70186e8c41 construction uses the P2 M Formalism L2 Global Theory Theory Integral Lattice Density Rest C smul mul Vec  ea70186e8c41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L178-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/NormNatCoprime.lean#L178-L182

import Mathlib
import Definitions.hex_23.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IntegralityIffAwayAtD
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_ba.hex_52.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardIntegralLatticeExists
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestC
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
variable {D : D7}

theorem P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_smul_mulVec__ea70186e8c41 {N : ℕ} (c : D.host.E) (A : Matrix (Fin N) (Fin N) D.host.E) (v : Fin N → D.host.E) :
    (c • A).mulVec v = c • A.mulVec v := by sorry

alias «Formalism».«L2».«GlobalTheoryTheory».«IntegralLatticeDensity».«RestC».«smul_mulVec'» := P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestC_smul_mulVec__ea70186e8c41
