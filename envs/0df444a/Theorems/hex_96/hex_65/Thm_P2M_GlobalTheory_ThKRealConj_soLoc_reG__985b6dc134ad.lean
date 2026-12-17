-- Prove2me | Theorems.hex_96.hex_65.Thm_P2M_GlobalTheory_ThKRealConj_soLoc_reG__985b6dc134ad
-- name    : P2M_GlobalTheory_ThKRealConj_soLoc_reG__985b6dc134ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:57:51.329036+00:00
-- url     : https://prove2.me/theorems/96655f0d-a7b4-53ae-bd40-2feba6a5030d
-- title:
--   P2 M Global Theory Th KReal Conj so Loc re G  985b6dc134ad: P2 M Global Theory Th KReal Conj so Loc re G  985b6dc134ad
-- statement:
--   The P2 M Global Theory Th KReal Conj so Loc re G  985b6dc134ad construction uses the P2 M Global Theory Th KReal Conj so Loc re G  985b6dc134ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDataRestrictionUnique.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedDataRestrictionUnique.lean#L29-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionSystemsConjArchimedeanUnitaryStatement
import Definitions.hex_19.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianCartanInvolutionSystemsConjugateArcStatement
import Definitions.hex_ed.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapsRelevantSpaceStatement
import Definitions.hex_e9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedeanStatement
import Definitions.hex_d4.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralArchimedeanInvariantStatement
import Definitions.hex_99.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataRestrictionUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKRealConj

theorem P2M_GlobalTheory_ThKRealConj_soLoc_reG__985b6dc134ad {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {a a' : ℕ} (G : Geo σ a a') (V : Spc F E a) (V' : Spc F E a') (W : Spc F E (a + a')) (ψ : AddChar (AF F) ℂ) {v : Pl F}
    (t : E →ₐ[F] Fv F v) : (reG G V V' W).M'.SoLoc ψ t = G.M'.SoLoc ψ t := by sorry

alias «GlobalTheory».«ThKRealConj».«soLoc_reG'» := P2M_GlobalTheory_ThKRealConj_soLoc_reG__985b6dc134ad
