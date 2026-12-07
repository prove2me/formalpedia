-- Prove2me | Theorems.hex_88.hex_c8.Thm_PositivityTheory_Rg_BcB_F_FinConv_isOpen_levelSub
-- name    : PositivityTheory.Rg.BcB.F.FinConv.isOpen_levelSub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:32:14.72273+00:00
-- url     : https://prove2.me/theorems/88c87b43-75bb-50eb-b2ca-b6cc279622ca
-- title:
--   Fin Conv: is Open level Sub
-- statement:
--   The Fin Conv construction uses the is Open level Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PFinConv.lean#L247-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PFinConv.lean#L247-L267

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_61.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralPointsOpenCompactStatement
import Definitions.hex_10.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyNrmLTwConj
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem PositivityTheory.Rg.BcB.F.FinConv.isOpen_levelSub {S : Set (Pl E)}
    (hmul : ∀ (i : Slot S) (x y : Gf E a b), i.cp a b (x * y) = i.cp a b x * i.cp a b y)
    (hcont : ∀ i : Slot S, Continuous (i.cp a b))
    (hK : ∀ x, x ∈ (Kf E a).prod (Kf E b) ↔ ∀ i : Slot S, i.cp a b x ∈ K2 a b i.pl)
    (L : ∀ i : Slot S, Subgroup (GLw a i.pl × GLw b i.pl))
    (hL : ∀ i, IsOpen (L i : Set (GLw a i.pl × GLw b i.pl)) ∧ L i ≤ K2 a b i.pl)
    (hLe : ∀ᶠ i in cofinite, L i = K2 a b i.pl) : IsOpen (levelSub hmul L : Set (Gf E a b)) := by sorry
