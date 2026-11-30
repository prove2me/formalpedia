-- Prove2me | Theorems.hex_b9.hex_5e.Thm_KoanaKPaths_Machine_Trial_graphLayers_runs
-- name    : KoanaKPaths.Machine.Trial.graphLayers_runs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-18T08:21:31.291407+00:00
-- url     : https://prove2.me/theorems/b95e6b07-83a8-407a-9922-c79ca5a18b33
-- title:
--   Evaluate all graph-sketch layers for one fixed random trial
-- statement:
--   Let $k\ge1$ and let the native base state be ready for a graph's stored arc list: graph headers, unary templates and arc records are initialized, and all computation scratch stacks are empty. Load a prescribed trial bit string $\omega$ into the cached-sign state, decoding labels $\sigma$ and sketch signs $R$. The graph-layers program replaces the empty previous-layer database by
--   $$
--   \bigl(\operatorname{denseLayer}(k,v,a)\bigr)_{v<n,\,a<k}
--   $$
--   as framed arrays in vertex-major, state-minor order. Apart from this database, the entire labeled state is preserved. Its running time is at most
--   $$
--   C_{\rm first}(n,k)+C_{\rm layers}(n,k,m),
--   $$
--   where the first term is the verified first-layer budget and the second is the verified driver budget for the remaining $k-1$ layers, with $m$ stored arcs. This is the full exterior-DP stage of a trial.
-- source:
--   T. Koana, Approximate Counting of k-Paths in O*(2^k) Time, STOC 2027 submission #953, October 2026, §3.2 (printed pp. 8–9 / PDF pp. 9–10) and §4.1 (printed p. 9 / PDF p. 10), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/953.pdf. Native implementation: Solutions/GraphLayers.lean, line 19; source snapshot SHA-256 a6ddb9a180723e03cc2805157309bca42456b0503887eef9fe691a4fa9cd3fa0.

import Definitions.hex_54.hex_a8.Def_HypergraphUnreliability_FPRAS_Machine
import Definitions.hex_60.hex_67.Def_IntMul_SS_Defs1
import Definitions.hex_a6.hex_97.Def_IntMul_SS_Defs2
import Definitions.hex_0e.hex_0f.Def_KoanaKPaths_BitStackAdapter
import Definitions.hex_c8.hex_78.Def_KoanaKPaths_ExteriorCoordinates
import Definitions.hex_27.hex_59.Def_KoanaKPaths_GraphDP
import Definitions.hex_0b.hex_bc.Def_KoanaKPaths_Main_Estimator
import Definitions.hex_c5.hex_a9.Def_KoanaKPaths_Runtime_LiftNative
import Definitions.hex_08.hex_46.Def_KoanaKPaths_Runtime_NatParser
import Definitions.hex_95.hex_ef.Def_KoanaKPaths_Runtime_NativeProgram
import Definitions.hex_6a.hex_4f.Def_KoanaKPaths_Runtime_SubsetArrays
import Definitions.hex_f9.hex_e7.Def_KoanaKPaths_Runtime_TrialIndexing
import Definitions.hex_0c.hex_67.Def_KoanaKPaths_TapeSampling
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Nat.Size
import Theorems.hex_f9.hex_be.Thm_KoanaKPaths_Main_graph_dp_sketch
import Theorems.hex_64.hex_6d.Thm_NLogN_compile_correct
import Theorems.hex_dc.hex_73.Thm_NLogN_smul_runs
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8192
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem KoanaKPaths.Machine.Trial.graphLayers_runs :
∀ (I : List.{0} NLogN.Sym) (base : NLogN.IState KoanaKPaths.Machine.Trial.NS) {n k : Nat}
  (ω : Fin (KoanaKPaths.Main.trialBits n k) → Bool) (arcs : List.{0} (Prod.{0, 0} (Fin n) (Fin n)))
  (hk : @LE.le.{0} Nat instLENat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) k)
  (hr : @KoanaKPaths.Machine.Trial.Ready n k base arcs),
  @NLogN.IRuns KoanaKPaths.Machine.Wedge.NS (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) I
    KoanaKPaths.Machine.Wedge.prog KoanaKPaths.Machine.Trial.graphLayers
    (@KoanaKPaths.Machine.Trial.labeledState n k base ω)
    (@NLogN.IState.upd KoanaKPaths.Machine.Trial.NS (@KoanaKPaths.Machine.Trial.labeledState n k base ω)
      KoanaKPaths.Machine.Matrix.Prev
      (KoanaKPaths.Machine.ArrayLookup.frames
        (@KoanaKPaths.Main.matrixArrays n k
          (@KoanaKPaths.Main.denseLayer n k k arcs
            (@Prod.fst.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                  (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)))
                (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                (fun (x : Fin (KoanaKPaths.Main.trialBits n k) → Bool) =>
                  Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                    (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)))
                  (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                  (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))
                  (@Equiv.instEquivLike.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                    (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))))
                (KoanaKPaths.Main.trialEquiv n k) ω))
            (@Prod.snd.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)
              (@DFunLike.coe.{1, 1, 1}
                (Equiv.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                  (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)))
                (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                (fun (x : Fin (KoanaKPaths.Main.trialBits n k) → Bool) =>
                  Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))
                (@EquivLike.toFunLike.{1, 1, 1}
                  (Equiv.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                    (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k)))
                  (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                  (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))
                  (@Equiv.instEquivLike.{1, 1} (Fin (KoanaKPaths.Main.trialBits n k) → Bool)
                    (Prod.{0, 0} (KoanaKPaths.Main.Labels n k) (KoanaKPaths.Main.SketchSigns n k k))))
                (KoanaKPaths.Main.trialEquiv n k) ω))
            k))))
    (@HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@instHAdd.{0} Nat instAddNat) (KoanaKPaths.Machine.Trial.firstLayerCost n k)
      (KoanaKPaths.Machine.Trial.layerDriverCost n k (@List.length.{0} (Prod.{0, 0} (Fin n) (Fin n)) arcs))) := by sorry
