-- Prove2me | Theorems.hex_5a.hex_e1.Thm_GlobalTheory_ColNorms_LastDatum_smallDatum_xiCpl2
-- name    : GlobalTheory.ColNorms.LastDatum.smallDatum_xiCpl2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:28:23.415486+00:00
-- url     : https://prove2.me/theorems/5ae13136-e612-50aa-8382-50739ba4b483
-- title:
--   Last Datum: small Datum xi Cpl2
-- statement:
--   The Last Datum construction uses the small Datum xi Cpl2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantEighth.lean#L107-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantEighth.lean#L107-L134

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_41.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSixth
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecond
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_ef.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantEighth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.LastDatum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory.TopStep

theorem GlobalTheory.ColNorms.LastDatum.smallDatum_xiCpl2 : ∀ (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), Hyp N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ (p : ChPt (R := N.R) sel mu u (N.R.m - 2 + 1)) (d : RowPt Pr N.R sel mu), ∀ Y ∈ ybSet sel mu cst p.deco.1.N, SmallDatum (Sall sel mu u) p.deco.1.N (tilQ sel mu u d).1.N (Pr.T u * (Pr.g 0 * Pr.g 1)) (XiCpl2 Ch sel mu cst (N.R.m - 2) p Y d) 1 := by sorry
