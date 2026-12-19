-- Prove2me | Theorems.hex_7b.hex_36.Thm_Ad3P_CuspidalityAtInfinity_sph_eig
-- name    : Ad3P.CuspidalityAtInfinity.sph_eig
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:43:44.191229+00:00
-- url     : https://prove2.me/theorems/7b362f6a-2512-5010-a460-c5c33f036b40
-- title:
--   Cuspidality At Infinity: sph eig
-- statement:
--   The Cuspidality At Infinity construction uses the sph eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L220-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L220-L242

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel

theorem Ad3P.CuspidalityAtInfinity.sph_eig (w : Ad3.Pl) (hg : UpperTheory.V.Af.Smo.GoodAt w (UpperTheory.V.Af.Smo.psiL w)) (ν : (Ad3.Qv w)ˣ →* ℂˣ)
    (j : ℕ) (hj : j ≤ 3) (x : GL (Fin 3) (Ad3.Qv w)) :
    ∑ᶠ c : GL (Fin 3) (Ad3.Qv w) ⧸ GlobalTheory.LFun.KGL w 3,
      Formalism.UG.Tj ℂ 3 (Formalism.UG.Ov ℚ w) (GLnLocal.uniformizer (Ad3.Qv w) : Ad3.Qv w) j c.out *
        Ad3.sphW (localAdelicChar ℚ w) ν (x * c.out) =
      GlobalTheory.LFun.satEig (Formalism.UG.qV ℚ w) 3 {ν (unifUnit (Ad3.Qv w)), 1, (ν (unifUnit (Ad3.Qv w)))⁻¹} j *
        Ad3.sphW (localAdelicChar ℚ w) ν x := by sorry
