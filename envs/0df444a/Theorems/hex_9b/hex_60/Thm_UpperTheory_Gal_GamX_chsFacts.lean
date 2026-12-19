-- Prove2me | Theorems.hex_9b.hex_60.Thm_UpperTheory_Gal_GamX_chsFacts
-- name    : UpperTheory.Gal.GamX.chsFacts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T02:00:42.75587+00:00
-- url     : https://prove2.me/theorems/9b607488-b7a8-5dab-a82b-cce347b42f8f
-- title:
--   Gam X: chs Facts
-- statement:
--   The Gam X construction uses the chs Facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/ChsFacts.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/MixedUnlinkedExponents/ChsFacts.lean#L92-L99

import Definitions.hex_7b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_ValsExtOf
import Definitions.hex_19.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_MixedUnlinkedExponents_ChsFacts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.HenQ UpperTheory.V.Z.Bc UpperTheory.V.Published
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL UpperTheory.Zero.LLC UpperTheory.V.Z.Inf UpperTheory.V.Z.Gam UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
open GroundTheory.Global.SemiLocal
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory UpperTheory.Gal UpperTheory.Gal.GamX

theorem UpperTheory.Gal.GamX.chsFacts : ChsFacts := by sorry
