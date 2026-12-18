-- Prove2me | Theorems.hex_9b.hex_f7.Thm_GlobalTheory_GroupBplus_mem_opn_of_specializes
-- name    : GlobalTheory.GroupBplus.mem_opn_of_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:01.941161+00:00
-- url     : https://prove2.me/theorems/9bf74a16-df51-59e8-b29f-99edea77ad34
-- title:
--   Group Bplus: mem opn of specializes
-- statement:
--   The Group Bplus construction uses the mem opn of specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOpnOfSpecializes.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOpnOfSpecializes.lean#L32-L36

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsNatDiagIffIsDiag
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointPullbackComparison
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_8b.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpnOfSpecializes
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LocM GlobalTheory.MixedLocalChains GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.GroupBplus
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}

theorem GlobalTheory.GroupBplus.mem_opn_of_specializes (Z : Mdl Y i₀) [IsOpenImmersion (Y Z.i).j] {v : Z.X} {U : Set Z.X} (hU : IsOpen U)
    (hne : U.Nonempty) (hv : ∀ u ∈ U, v ⤳ u) : v ∈ Z.opn := by sorry
