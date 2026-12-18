-- Prove2me | Theorems.hex_78.hex_f0.Thm_GlobalTheory_MixedLocalChains_ck_frob
-- name    : GlobalTheory.MixedLocalChains.ck_frob
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:20:52.299484+00:00
-- url     : https://prove2.me/theorems/78f05d99-f6b6-5a3c-9c18-e476ce150dd0
-- title:
--   Mixed Local Chains: ck frob
-- statement:
--   The Mixed Local Chains construction uses the ck frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFrobeniusScaling.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFrobeniusScaling.lean#L20-L43

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfHomPull
import Definitions.hex_b8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalModelTrivializingBlowupStatement
import Definitions.hex_20.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapDegreeFinitePullbackStatement
import Definitions.hex_31.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassPullbackFibreDegreeStatement
import Definitions.hex_e7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLiftPullbackStatement
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KillingElementPullbackStatement
import Definitions.hex_dc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFrobeniusScalingStatement
import Definitions.hex_e0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScaling
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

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
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains

theorem GlobalTheory.MixedLocalChains.ck_frob : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (P P' : Pres B) (g : Γ(B.X, ⊤)), IsRootOfP p g p → Kills g P.mod → IsFrob p P.mod P'.mod → ∀ k : ℕ, P'.ck p k = ((p : ℚ) ^ k) • P.ck p k := by sorry
