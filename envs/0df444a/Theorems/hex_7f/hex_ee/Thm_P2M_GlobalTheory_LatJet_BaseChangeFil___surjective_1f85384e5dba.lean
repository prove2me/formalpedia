-- Prove2me | Theorems.hex_7f.hex_ee.Thm_P2M_GlobalTheory_LatJet_BaseChangeFil___surjective_1f85384e5dba
-- name    : P2M_GlobalTheory_LatJet_BaseChangeFil___surjective_1f85384e5dba
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:10:30.322017+00:00
-- url     : https://prove2.me/theorems/7feee527-35d9-54b7-8989-59dae63aeef9
-- title:
--   P2 M Global Theory Lat Jet Base Change Fil   surjective 1f85384e5dba: P2 M Global Theory Lat Jet Base Change Fil   surjective 1f85384e5dba
-- statement:
--   The P2 M Global Theory Lat Jet Base Change Fil   surjective 1f85384e5dba construction uses the P2 M Global Theory Lat Jet Base Change Fil   surjective 1f85384e5dba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackFirst.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetFamilyPullbackFirst.lean#L38-L39

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_18.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMorphismIsBaseChangeStatement
import Definitions.hex_4f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieFiltrationSpannedCorrespondenceStatement
import Definitions.hex_e5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentDividedPowersCompatibleStatement
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFamilyPullbackFirst
import Theorems.hex_37.hex_8f.Thm_P2M_GlobalTheory_LatJet_JetRing___surjective_146c1c7ec0a3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult DividedPowers GlobalTheory.LatJet
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatJet GlobalTheory.LatJet.BaseChangeFil
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Type} [Fintype I] {n : ℕ}

theorem P2M_GlobalTheory_LatJet_BaseChangeFil___surjective_1f85384e5dba (J : JetRing R I n) : Function.Surjective J.π := by sorry

alias «GlobalTheory».«LatJet».«BaseChangeFil».«π_surjective» := P2M_GlobalTheory_LatJet_BaseChangeFil___surjective_1f85384e5dba
