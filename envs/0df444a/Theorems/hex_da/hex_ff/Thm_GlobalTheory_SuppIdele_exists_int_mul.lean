-- Prove2me | Theorems.hex_da.hex_ff.Thm_GlobalTheory_SuppIdele_exists_int_mul
-- name    : GlobalTheory.SuppIdele.exists_int_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:02:55.729434+00:00
-- url     : https://prove2.me/theorems/daffc0b6-5e60-5161-b5fe-12bd067f4d53
-- title:
--   Supp Idele: exists int mul
-- statement:
--   The Supp Idele construction uses the exists int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSupportedIdele.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSupportedIdele.lean#L16-L26

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
open GlobalTheory GlobalTheory.SuppIdele
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.SuppIdele.exists_int_mul (a : 𝓞 F) (ha : a ≠ 0) (z : FiniteAdeleRing (𝓞 F) F)
    (hz : ∀ w : HeightOneSpectrum (𝓞 F), Valued.v (z w) ≤ w.intValuation a) :
    ∃ x ∈ intAd F, z = (a : F) • x := by sorry
