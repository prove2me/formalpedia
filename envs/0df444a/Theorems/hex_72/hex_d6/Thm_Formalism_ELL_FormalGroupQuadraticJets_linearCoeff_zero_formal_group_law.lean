-- Prove2me | Theorems.hex_72.hex_d6.Thm_Formalism_ELL_FormalGroupQuadraticJets_linearCoeff_zero_formal_group_law
-- name    : Formalism.ELL.FormalGroupQuadraticJets.linearCoeff_zero_formal_group_law
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:17:50.842891+00:00
-- url     : https://prove2.me/theorems/72d6aedc-fadb-4dd1-b397-aa1c8cb06831
-- title:
--   Formal Group Quadratic Jets: linear Coeff zero formal group law
-- statement:
--   The Formal Group Quadratic Jets construction uses the linear Coeff zero formal group law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsTwo.lean#L193-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/JetsTwo.lean#L193-L195

import Definitions.hex_a9.hex_10.Def_Formalism_EllipticTorsion_JetsCube
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.FormalGroupQuadraticJets
open Formalism.G.LogCR
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem Formalism.ELL.FormalGroupQuadraticJets.linearCoeff_zero_formal_group_law (F : FormalGroup (Formalism.G.unitBall K)) : ccd 0 (FK F).toPowerSeries = 1 := by sorry
