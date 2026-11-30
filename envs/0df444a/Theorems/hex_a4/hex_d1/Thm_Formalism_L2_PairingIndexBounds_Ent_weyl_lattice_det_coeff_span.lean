-- Prove2me | Theorems.hex_a4.hex_d1.Thm_Formalism_L2_PairingIndexBounds_Ent_weyl_lattice_det_coeff_span
-- name    : Formalism.L2.PairingIndexBounds.Ent.weyl_lattice_det_coeff_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:28:30.862541+00:00
-- url     : https://prove2.me/theorems/a4d11141-5230-5bdb-8ba6-aa547a75343d
-- title:
--   Ent: weyl lattice det coeff span
-- statement:
--   The Ent construction uses the weyl lattice det coeff span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L547-L556
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L547-L556

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend

theorem Formalism.L2.PairingIndexBounds.Ent.weyl_lattice_det_coeff_span : WeylLatticeInDetCoeffSpan := by sorry
