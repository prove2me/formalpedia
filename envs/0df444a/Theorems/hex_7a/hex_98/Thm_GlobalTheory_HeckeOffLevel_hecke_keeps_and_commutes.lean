-- Prove2me | Theorems.hex_7a.hex_98.Thm_GlobalTheory_HeckeOffLevel_hecke_keeps_and_commutes
-- name    : GlobalTheory.HeckeOffLevel.hecke_keeps_and_commutes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:55.56351+00:00
-- url     : https://prove2.me/theorems/7a9871b8-109f-59a7-abbe-b56fc5f0a6d0
-- title:
--   Hecke Off Level: hecke keeps and commutes
-- statement:
--   The Hecke Off Level construction uses the hecke keeps and commutes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeKeepsAndCommutes.lean#L75-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeKeepsAndCommutes.lean#L75-L96

import Mathlib
import Definitions.hex_d4.hex_d4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarSectionLift
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_59.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeKeepsAndCommutes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeOffLevel
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {L : LevDat D.host.E ℂ V.rank}
variable {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
  {S : Finset (HeightOneSpectrum (𝓞 D.host.F))} {Q : HeightOneSpectrum (𝓞 D.host.E)} {d : List ℤ} {Rp : Finset (GA D V)}

theorem GlobalTheory.HeckeOffLevel.hecke_keeps_and_commutes : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks), R.toLevCh.Is A.μ0 → R.models_inf → ∀ (i : Fin D.R.m) (Q : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ) (Rp : Finset (GA D (Wc D i))), GlobalTheory.IndefiniteRowSideFullHecke.AdelicScalarSectionLift.IsHecke R i Q d Rp → (∀ σ, ∀ U ∈ R.Wall i σ, heckeOn (R.MW i σ) Rp U ∈ R.Wall i σ) ∧ ∀ (g0 : G0 R.Pg D.R.r) (Φ : GA D (Wc D i) → ℂ), Lev.HasType (Wc D i) (R.βW i) (R.datWp i R.triv) Φ → actL (Wc D i) (R.βW i) (R.datWp i R.triv) g0 (heckeLin (Wc D i) Rp Φ) = heckeLin (Wc D i) Rp (actL (Wc D i) (R.βW i) (R.datWp i R.triv) g0 Φ) := by sorry
