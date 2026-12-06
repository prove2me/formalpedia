-- Prove2me | Theorems.hex_b0.hex_ac.Thm_UpperTheory_V_Hi_JEx_char_triv
-- name    : UpperTheory.V.Hi.JEx.char_triv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:14:57.434434+00:00
-- url     : https://prove2.me/theorems/b0ac47a2-f6a1-519c-b272-6d727791b6e3
-- title:
--   JEx: char triv
-- statement:
--   The JEx construction uses the char triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/EqOnTors.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/HeckePolynomialTorsion/EqOnTors.lean#L19-L33

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_8c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilGroupDenseInGaloisGroup
import Definitions.hex_3b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegreeStatement
import Definitions.hex_5f.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_EqOnTors
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w)

theorem UpperTheory.V.Hi.JEx.char_triv {a : Weil h →* (w.adicCompletion F)ˣ} (ha : IsLocalArtin h a) {B : Type} [Group B]
    (χ : Dec (F := F) A →* B) (hχ : IsLocallyConstant χ) (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → χ g = 1)
    (s : Weil h) (hs : a s = unif _) (h1 : χ (Subgroup.inclusion (Weil_le_Dec h) s) = 1) : χ = 1 := by sorry
