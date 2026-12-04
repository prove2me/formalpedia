-- Prove2me | Theorems.hex_d5.hex_dc.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_cut_mul_one
-- name    : Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.cut_mul_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:45:39.592979+00:00
-- url     : https://prove2.me/theorems/d5dc87f3-15d8-51bc-a140-877fc759b20f
-- title:
--   Scaled Lattice Norms: cut mul one
-- statement:
--   The Scaled Lattice Norms construction uses the cut mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L331-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/FamilyStatementOfScaledLemmas.lean#L331-L334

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] [NumberField.IsTotallyComplex K]

theorem Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.cut_mul_one {G : Type} [Group G] (A : HLat K) (ρ : Representation K G A.V)
    (a b : MonoidAlgebra K G) (hb : ρ.asAlgebraHom b = 1) (M : Submodule (𝓞 K) A.V) :
    cut A ρ (a * b) M = cut A ρ a M := by sorry
