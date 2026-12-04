-- Prove2me | Theorems.hex_50.hex_8a.Thm_GlobalTheory_GalOfCusp_Model_pure_cyc
-- name    : GlobalTheory.GalOfCusp.Model.pure_cyc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:25:09.113485+00:00
-- url     : https://prove2.me/theorems/508a8eba-62c5-559a-a0cc-6043859d996f
-- title:
--   Model: pure cyc
-- statement:
--   The Model construction uses the pure cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsPolarizedOne.lean#L118-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsPolarizedOne.lean#L118-L122

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_40.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsPolarizedOne_b0da6ee50de5d1d5
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_GalOfCusp_IsAttached_tempered
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.GalOfCusp.Model
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] [IsCMField E]
  {l : ℕ} [Fact l.Prime]
omit [IsCMField E]

theorem GlobalTheory.GalOfCusp.Model.pure_cyc {w : HeightOneSpectrum (𝓞 E)} (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) {A : ValuationSubring Ω}
    (h : IsPlaceOver A w) (ι : Qbar l ≃+* ℂ) :
    ((wdOf h hl ι ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (cyc E Ω l))).lpTw (((-2 : ℤ) : ℝ) / 2)).tempered := by sorry
