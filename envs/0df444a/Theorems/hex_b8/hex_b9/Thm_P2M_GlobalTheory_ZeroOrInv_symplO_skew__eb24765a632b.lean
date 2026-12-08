-- Prove2me | Theorems.hex_b8.hex_b9.Thm_P2M_GlobalTheory_ZeroOrInv_symplO_skew__eb24765a632b
-- name    : P2M_GlobalTheory_ZeroOrInv_symplO_skew__eb24765a632b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T05:47:30.72848+00:00
-- url     : https://prove2.me/theorems/b8b9f4aa-2542-535d-9709-e10ca5b8be25
-- title:
--   P2 M Global Theory Zero Or Inv sympl O skew  eb24765a632b: P2 M Global Theory Zero Or Inv sympl O skew  eb24765a632b
-- statement:
--   The P2 M Global Theory Zero Or Inv sympl O skew  eb24765a632b construction uses the P2 M Global Theory Zero Or Inv sympl O skew  eb24765a632b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiVacuumOperatorZeroOrLeftInvertible.lean#L53-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BiVacuumOperatorZeroOrLeftInvertible.lean#L53-L54

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_b2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiCombEqLOpROp
import Definitions.hex_89.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletedHomLatticeStableSplitIdempotent
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_9a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSplitPlacesActsBySignsStatement
import Definitions.hex_22.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsolateAbstractStatement
import Definitions.hex_ad.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiVacuumOperatorZeroOrLeftInvertible
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl ValuativeRel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ZeroOrInv
open GlobalTheory.LatVac
variable {D : D7} (ψ : AddChar (AF D.host.F) ℂ) (A S A' : HSp D)

theorem P2M_GlobalTheory_ZeroOrInv_symplO_skew__eb24765a632b (T T' : HSp D) (x y : WO T T') : symplO T T' y x = -symplO T T' x y := by sorry

alias «GlobalTheory».«ZeroOrInv».«symplO_skew'» := P2M_GlobalTheory_ZeroOrInv_symplO_skew__eb24765a632b
