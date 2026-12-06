-- Prove2me | Theorems.hex_92.hex_e5.Thm_GlobalTheory_HolDict_BaseFrame_baseFr_of
-- name    : GlobalTheory.HolDict.BaseFrame.baseFr_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:51.957586+00:00
-- url     : https://prove2.me/theorems/92e5ccae-840e-5356-beaf-24af5f997076
-- title:
--   Base Frame: base Fr of
-- statement:
--   The Base Frame construction uses the base Fr of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFrameOfRealizationModels.lean#L172-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseFrameOfRealizationModels.lean#L172-L260

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormal
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_65.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitary
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_53.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddSmulMemUnitary
import Definitions.hex_43.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFrameOfRealizationModels
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.BaseFrame
open ReciprocityTheory.ChartRestriction.G.FD
variable {D : D7}

theorem GlobalTheory.HolDict.BaseFrame.baseFr_of {V W : HSp D} (hV : V = W) {S : D.what₂.Tau → SPar} (M : DSModel W S) {θ : InfFam D} (hθ : IsInfFam θ)
    {r : ℕ} (hr : V.rank = r) (hr' : W.rank = r) {Comp : Type} {X : Comp → Data D.host.E r}
    {dict : GA D V → Σ k, Frame (X k).Ψ r} {Kf : Subgroup (GA D V)}
    {th : ∀ c, (X c).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} (hth : ∀ k τ, IsInfEmb τ.1 (th k τ))
    (hd : DictIsUnif V dict Kf th hr) {x₀ : (D.host.E →+* ℂ) → Matrix (Fin r) (Fin r) ℂ} (hx : IsModelBaseFrameFamily M hr' x₀)
    (hΨ : ∀ k ρ, tauE D ρ ∈ (X k).Ψ) (hW : ∀ k, ModelW V hr (X k)) (ho : ∀ k, IsOrthogonalFrame (X k) x₀)
    (hf : ∀ h, ∃ γ ∈ GQ V, ∀ τ : (X (dict h).1).Ψ, mat (dict h).2 τ =
      Matrix.reindex (finCongr hr) (finCongr hr) (archM V (th (dict h).1 τ) (γ * h)) * x₀ τ.1) :
    BaseFr M θ hr' (castDict hV dict) := by sorry
