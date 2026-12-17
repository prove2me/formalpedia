-- Prove2me | Theorems.hex_85.hex_02.Thm_GlobalTheory_UPoinc_GFib_TT_le_HH_of_uIsLab
-- name    : GlobalTheory.UPoinc.GFib.TT_le_HH_of_uIsLab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:09:31.709774+00:00
-- url     : https://prove2.me/theorems/85028a28-9172-504d-b87f-75d74e737cd0
-- title:
--   GFib: TT le HH of u Is Lab
-- statement:
--   The GFib construction uses the TT le HH of u Is Lab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledUnitaryTraitsLatticesEquivConnectedFibre.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LabelledUnitaryTraitsLatticesEquivConnectedFibre.lean#L27-L42

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorPartTorusExtension
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsExt
import Definitions.hex_6a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusRankEqRankThetaGroupOfPointPerpStatement
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGroupOfPointEqAlongModelHomStatement
import Definitions.hex_76.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsSurjectiveKernelStatement
import Definitions.hex_46.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryEndomorphismsTorsionExtendSemiAbelianStatement
import Definitions.hex_6f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeUnitaryClassicalTraitCentreStatement
import Definitions.hex_3a.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreConstPreconnectedStatement
import Definitions.hex_ee.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterLatticeAtFibreUniqueUpToIsoStatement
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_eb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelledUnitaryTraitsLatticesEquivConnectedFibre
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
open GlobalTheory.Poinc.FibLat
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.GFib

theorem GlobalTheory.UPoinc.GFib.TT_le_HH_of_uIsLab {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    {l : Geo.Tor.Level H} {Xo : Moduli D l} {cf : Coeff l} {C : UCompact Xo cf} (X : USetup C) {p : ℕ} [Fact p.Prime]
    {z : X.M.Z} (ct : UCTrait X p z) (yy : X.S.Gam →+ ModN (X.S.r * X.S.N) ct.T.P.D.toPre.X) (h : UIsLab X ct yy)
    (hker : yy.ker = X.S.HH X.M z) : X.S.TT X.M z ≤ X.S.HH X.M z := by sorry
