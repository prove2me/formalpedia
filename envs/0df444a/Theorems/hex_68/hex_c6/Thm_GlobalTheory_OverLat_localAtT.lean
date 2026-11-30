-- Prove2me | Theorems.hex_68.hex_c6.Thm_GlobalTheory_OverLat_localAtT
-- name    : GlobalTheory.OverLat.localAtT
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:13:39.725386+00:00
-- url     : https://prove2.me/theorems/68c6959e-cab5-556f-a13e-ad83a62360a3
-- title:
--   Over Lat: local At T
-- statement:
--   The Over Lat construction uses the local At T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L250-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemLocLatOverLat.lean#L250-L390

import Mathlib
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OverLatticeIffSelfDualOverBase
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_66.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobalStatement
import Definitions.hex_97.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLatticeVectorApproxAllFinitePlacesStatement
import Definitions.hex_2c.hex_22.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemDualSetOfMemSpan
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DualOfDualFrames
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ImportsExtra
import Definitions.hex_e6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSplittingOfCharacter
import Definitions.hex_8b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAddEquivField
import Definitions.hex_96.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSecondFunctional
import Definitions.hex_ae.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemIff
import Definitions.hex_71.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemRangeBcOfTransposeMulEqOne
import Definitions.hex_96.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocLatOverLat
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverLat
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection GlobalTheory.OverCompare
open scoped TensorProduct
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem GlobalTheory.OverLat.localAtT (L : ColLevel R F E sp gp C A clsLat) (N : Submodule (𝓞 E) (Fin R.k → E))
    (v : HeightOneSpectrum (𝓞 F)) (hv : (A.T : 𝓞 F) ∈ v.asIdeal)
    {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
    (hs : IsSplitting sp.cm.sig v s)
    (hfac : ∀ x : locLat v (dualLb L), (∀ i, prP s (x.1 i) = 0) → L.fT v hv x = 0)
    (ε : L.fM v hv ≃+ IsLocalRing.ResidueField (v.adicCompletionIntegers F))
    (hε : ∀ (a : intV E v) (a' : v.adicCompletionIntegers F), (a' : v.adicCompletion F) = prP s a →
      ∀ m, ε (a • m) = a' • ε m)
    (iso : Nonempty ((locLat v (dualLb L) ⧸ (locLat v L.Lb).submoduleOf (locLat v (dualLb L))) ≃ₗ[intV E v]
      (intV E v ⧸ primeOf (prP s)) × (intV E v ⧸ primeOf (prPbar s))))
    (hle : locLat v L.Lb ≤ locLat v (dualLb L))
    (hker : ∀ x : locLat v (dualLb L), L.fT v hv x = 0 → e₁ hs • x.1 ∈ locLat v L.Lb)
    (hN : ∀ y, y ∈ locLat v N ↔ y ∈ locLat v (dualLb L) ∧ e₂ hs • y ∈ locLat v L.Lb) :
    LocalAtT L N v hv s := by sorry
