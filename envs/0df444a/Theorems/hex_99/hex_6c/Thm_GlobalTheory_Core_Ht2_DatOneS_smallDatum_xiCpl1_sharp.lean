-- Prove2me | Theorems.hex_99.hex_6c.Thm_GlobalTheory_Core_Ht2_DatOneS_smallDatum_xiCpl1_sharp
-- name    : GlobalTheory.Core.Ht2.DatOneS.smallDatum_xiCpl1_sharp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:59.229361+00:00
-- url     : https://prove2.me/theorems/996c71c4-d7b4-5deb-acbb-ed240d794850
-- title:
--   Dat One S: small Datum xi Cpl1 sharp
-- statement:
--   The Dat One S construction uses the small Datum xi Cpl1 sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstCoupledKernelFiniteDatumLevelSize.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FirstCoupledKernelFiniteDatumLevelSize.lean#L15-L46

import Mathlib
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSeventh
import Definitions.hex_08.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BadPrimesSharp
import Definitions.hex_3d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MovedDatumSmallTypePrimeAnyLevelStatement
import Definitions.hex_ba.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstCoupledKernelFiniteDatumLevelSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.Core.Ht2.DatOneS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder

theorem GlobalTheory.Core.Ht2.DatOneS.smallDatum_xiCpl1_sharp : ∀ (CY : ℝ) (D : D7) (N : NumDatum) (X : Fields) (s : Seam D X) (Pr : Primes X) (W : Wts X Pr.Word N.R) (Ch : Chars X Pr N.R.m) (G : ChGlob X N.R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sg : Set ℕ) (mu : Tup X.F X.E X.K Sg) (cst : LocCst X (rowSG Pr sel mu)) (I : ChIdx X Pr N.R (QE sel (mu : Chr X.F X.E X.K))) (dl : ℂ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (pl : RPl N.R ≃ X.Tau) (u : Pr.Word) (δ : Code N), HypS CY N s W Ch G sel mu cst I dl χ cD pl u δ → ∀ (al : I.β (N.R.m - 2)) (p₀ : ChPt (R := N.R) sel mu u (N.R.m - 2)) (p : ChPt (R := N.R) sel mu u (N.R.m - 2 + 1)) (Y : Set (Sp X.E (N.R.N (N.R.m - 2 + 1)))), SmallDatum (Sall sel mu u) p₀.deco.1.N p.deco.1.N (Pr.T u * (Pr.g 0 * Pr.g 1)) (XiCpl1 Ch sel mu cst I (N.R.m - 2) al p₀ p Y) 1 := by sorry
