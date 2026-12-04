-- Prove2me | Theorems.hex_c7.hex_61.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_scaled_lattice_nonzero_holds
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scaled_lattice_nonzero_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:35.238471+00:00
-- url     : https://prove2.me/theorems/c761cd0e-a91b-59c2-b933-9cb2cb8def62
-- title:
--   Scaled Lattice Norms: scaled lattice nonzero holds
-- statement:
--   The Scaled Lattice Norms construction uses the scaled lattice nonzero holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L397-L428
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L397-L428

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_4e.hex_2e.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ClosedPartStatementHolds
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.scaled_lattice_nonzero_holds (D : D7) : Formalism.MainNotions.PrimeDegreeVariant.Conclusion0 D := by sorry
