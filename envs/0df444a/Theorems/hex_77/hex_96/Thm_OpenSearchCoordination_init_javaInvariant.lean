-- Prove2me | Theorems.hex_77.hex_96.Thm_OpenSearchCoordination_init_javaInvariant
-- name    : OpenSearchCoordination.init_javaInvariant
-- status  : Proved
-- author  : @pitimespi
-- created : 2026-11-01T00:33:58.612315+00:00
-- url     : https://prove2.me/theorems/77963844-14e0-4e03-bef8-c484bbc29d32
-- title:
--   A freshly started node satisfies invariant()
-- statement:
--   For every election strategy `es`, node `n`, term `t` and cluster state `s` with `s.term ≤ t`: `(CoordinationState.init n t s).javaInvariant es`. The constructor, which a restart runs over the persisted current term `t` and last accepted state `s`, yields empty votes, no election and last published version 0, and these satisfy the five assertions of `invariant()` as soon as the persisted accepted term is at most the persisted current term.
-- source:
--   OpenSearch b2a54ba5c0defba3d1d20423e911d4bf920bab19: CoordinationState (constructor lines 84-106, isElectionQuorum 144-154, isPublishQuorum 156-158, setInitialState 180-204, handleStartJoin 213-255, handleJoin 264-339, handleClientValue 348-407, handlePublishRequest 416-460, handlePublishResponse 471-515, handleCommit 523-573, invariant 601-611, PersistedState.markLastAcceptedStateAsCommitted 703-728, commitVotingConfiguration 730-740, VoteCollection 750-814), server/src/main/java/org/opensearch/cluster/coordination/CoordinationState.java: https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/main/java/org/opensearch/cluster/coordination/CoordinationState.java#L64-L815; CoordinationMetadata.VotingConfiguration (lines 383-449, hasQuorum 405-409): https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/main/java/org/opensearch/cluster/coordination/CoordinationMetadata.java#L383-L449; ElectionStrategy (DEFAULT_INSTANCE lines 46-59, isElectionQuorum 68-88): https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/main/java/org/opensearch/cluster/coordination/ElectionStrategy.java#L44-L110; ClusterState.getVersionOrMetadataVersion (lines 239-244): https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/main/java/org/opensearch/cluster/ClusterState.java#L239-L244; Coordinator.ZEN1_BWC_TERM (line 134): https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/main/java/org/opensearch/cluster/coordination/Coordinator.java#L134; the messages StartJoinRequest.java, Join.java, PublishRequest.java, PublishResponse.java, ApplyCommitRequest.java in the same directory; test vectors from server/src/test/java/org/opensearch/cluster/coordination/CoordinationStateTests.java (https://github.com/opensearch-project/OpenSearch/blob/b2a54ba5c0defba3d1d20423e911d4bf920bab19/server/src/test/java/org/opensearch/cluster/coordination/CoordinationStateTests.java) and CoordinationMetadataTests.java (testVotingConfiguration)

import Definitions.hex_d5.hex_e9.Def_OpenSearchCoordination

theorem OpenSearchCoordination.init_javaInvariant {V : Type} (es : ElectionStrategy) (n : DiscoveryNode) (t : Nat) (s : ClusterState V)
    (h : s.term ≤ t) : (CoordinationState.init n t s).javaInvariant es := by sorry
