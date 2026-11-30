-- Prove2me | Theorems.hex_72.hex_39.Thm_GlobalTheory_FinalJoin_exists_prime_bar_piG
-- name    : GlobalTheory.FinalJoin.exists_prime_bar_piG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:29:21.532483+00:00
-- url     : https://prove2.me/theorems/7239f99f-b4fe-5b33-b1ec-3314cadeee00
-- title:
--   Final Join: exists prime bar pi G
-- statement:
--   The Final Join construction uses the exists prime bar pi G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotIsUnitNatCastPrimeRingOfIntegers.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/NotIsUnitNatCastPrimeRingOfIntegers.lean#L19-L49

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
import Definitions.hex_86.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotIsUnitNatCastPrimeRingOfIntegers
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.FinalJoin GlobalTheory.CompRat
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinalJoin

theorem GlobalTheory.FinalJoin.exists_prime_bar_piG (D : D7) (EX : ErrX D) (i : Fin 2) :
    ∃ P : HeightOneSpectrum (𝓞 D.host.K), ((D.host.g i : ℕ) : 𝓞 D.host.K) ∈ P.asIdeal ∧
      barE D (EX.piG i) ∈ P.asIdeal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) := by sorry
