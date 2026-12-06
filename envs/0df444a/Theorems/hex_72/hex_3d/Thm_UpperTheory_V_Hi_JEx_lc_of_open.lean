-- Prove2me | Theorems.hex_72.hex_3d.Thm_UpperTheory_V_Hi_JEx_lc_of_open
-- name    : UpperTheory.V.Hi.JEx.lc_of_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:54:39.053974+00:00
-- url     : https://prove2.me/theorems/723d8e4f-353f-5a4a-b941-918376ad3187
-- title:
--   JEx: lc of open
-- statement:
--   The JEx construction uses the lc of open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/HeckePolCoeff.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/HeckePolCoeff.lean#L74-L76

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_8d.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_KerTest
import Definitions.hex_fa.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_KillsLam
import Definitions.hex_14.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_OElRep
import Definitions.hex_93.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_FormRep
import Definitions.hex_b8.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarInj
import Definitions.hex_7d.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_PolarIffLam
import Definitions.hex_2c.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_MapApi
import Definitions.hex_0e.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_ExtDense
import Definitions.hex_6d.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepCont
import Definitions.hex_b1.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_dvrFinite
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Mathlib.RingTheory.Teichmuller
import Definitions.hex_27.hex_55.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HeckePolMap
import Definitions.hex_52.hex_63.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LocallyConstantOfKernel
import Definitions.hex_8e.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_HeckePolCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.AlgebraTools.Det
open UpperTheory.V.HV (Coef)
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx

theorem UpperTheory.V.Hi.JEx.lc_of_open {Γ B : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group B] (χ : Γ →* B)
    (h : IsOpen (χ.ker : Set Γ)) : IsLocallyConstant χ := by sorry
