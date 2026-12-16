-- Prove2me | Theorems.hex_ad.hex_ce.Thm_GlobalTheory_LevelFaithful_cong_of_trivial
-- name    : GlobalTheory.LevelFaithful.cong_of_trivial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:51:16.384953+00:00
-- url     : https://prove2.me/theorems/adce1fea-8ece-5b7a-91ef-717c61879226
-- title:
--   Level Faithful: cong of trivial
-- statement:
--   The Level Faithful construction uses the cong of trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionMulAndFaithfulFiniteGroup.lean#L97-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelActionMulAndFaithfulFiniteGroup.lean#L97-L138

import Mathlib
import Definitions.hex_97.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransp
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_29.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormNonvanishing
import Definitions.hex_62.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeOfDatumImageStatement
import Definitions.hex_dd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceOnSelfDualLatticeCompletionStatement
import Definitions.hex_0a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelActionMulAndFaithfulFiniteGroup
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped Matrix TensorProduct Pointwise
open GlobalTheory GlobalTheory.LevelFaithful
variable {D : D7}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.LevelFaithful.cong_of_trivial {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    (hβ : IsSDFrame V β Λ 1) {La : Type} [AddCommGroup La] [Module (𝓞 D.host.E) La]
    {ι : La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hι : LatEmb V ι) {M : ℕ} {Mb Mh : Ideal (𝓞 D.host.E)}
    (hprod : Mb * Mh = Ideal.span {(M : 𝓞 D.host.E)}) {c : 𝓞 D.host.E} (hc : c ∈ Mh) {f : La →ₗ[𝓞 D.host.E] La}
    (hd : ∀ a, f a - a ∈ Mb • (⊤ : Submodule (𝓞 D.host.E) La))
    (K : Matrix (Fin V.rank) (Fin V.rank) (FiniteAdeleRing (𝓞 D.host.F) D.host.F ⊗[D.host.F] D.host.E))
    (hcong : ∀ a ∈ Mh • (⊤ : Submodule (𝓞 D.host.E) La), ∃ w ∈ latGHat V 1,
      finVec V (ι (f a)) - K *ᵥ finVec V (ι a) = M • w) (a : La) :
    ∃ w ∈ latGHat V 1,
      (((1 : FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊗ₜ[D.host.F] ((c : 𝓞 D.host.E) : D.host.E)) *
        ((1 : FiniteAdeleRing (𝓞 D.host.F) D.host.F) ⊗ₜ[D.host.F] ((c : 𝓞 D.host.E) : D.host.E))) •
        (K *ᵥ finVec V (ι a) - finVec V (ι a)) = M • w := by sorry
