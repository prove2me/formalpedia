-- Prove2me | Theorems.hex_d5.hex_c8.Thm_GlobalTheory_KerRat_thDistC_class
-- name    : GlobalTheory.KerRat.thDistC_class
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:16:27.054122+00:00
-- url     : https://prove2.me/theorems/d5c8927d-1128-5873-9298-2b0bcbc3452d
-- title:
--   Ker Rat: th Dist C class
-- statement:
--   The Ker Rat construction uses the th Dist C class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RatTermOfRatStep.lean#L88-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RatTermOfRatStep.lean#L88-L109

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_6e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HomConjEquivMemHomAt
import Definitions.hex_13.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatTermOfRatStep
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
noncomputable section
open GlobalTheory GlobalTheory.KerRat

theorem GlobalTheory.KerRat.thDistC_class {X : Fields} (A : Amb X) {a b : ℕ} (Sa SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
    (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (mI : SB → X.E → X.K)
    (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ)
    (N : Submodule (𝓞 X.E) (Sp X.E a)) (fr : Frs X.E a SB) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (fr' : Frs X.E b SB) (c : ℕ)
    (x x' : HomE X.E a b) (h : x - x' ∈ mulLat c (homAt Sa N N')) :
    thDistC A Sa SB D sel mU mI lam lam' n N fr N' fr' c x = thDistC A Sa SB D sel mU mI lam lam' n N fr N' fr' c x' := by sorry
